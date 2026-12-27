<script>
	import { acts, log } from './state.js';
	let v = $state(false);
	let a = $state(0);
	let show = $state(false);
	let el;
	const get = () => v;
	const set = (x) => {
		log.push(`tracking ${$effect.tracking()}`, a);
		v = x;
	};
	function fire(x) {
		el.indeterminate = x;
		el.dispatchEvent(new Event('change', { bubbles: true }));
	}
	$effect(() => {
		log.push('effect');
		fire(true);
	});
	acts.vars = () => ({ v, a });
	acts.change = () => a++;
	acts.reveal = () => (show = true);
</script>

<input data-el type="checkbox" bind:this={el} bind:indeterminate={get, set} />
{#if show}{fire(false)}{/if}
