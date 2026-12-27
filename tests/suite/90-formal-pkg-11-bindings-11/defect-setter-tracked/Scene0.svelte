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
		el.open = x;
		el.dispatchEvent(new Event('toggle', { bubbles: true }));
	}
	$effect(() => {
		log.push('effect');
		fire(true);
	});
	acts.vars = () => ({ v, a });
	acts.change = () => a++;
	acts.reveal = () => (show = true);
</script>

<details data-el bind:this={el} bind:open={get, set}><summary>s</summary></details>
{#if show}{fire(false)}{/if}
