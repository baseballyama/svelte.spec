<script>
	import { acts, log } from './state.js';
	let v = $state("x");
	let a = $state(0);
	let show = $state(false);
	let el;
	const get = () => v;
	const set = (x) => {
		log.push(`tracking ${$effect.tracking()}`, a);
		v = x;
	};
	function fire(x) {
		el.textContent = x;
		el.dispatchEvent(new Event('input', { bubbles: true }));
	}
	$effect(() => {
		log.push('effect');
		fire("y");
	});
	acts.vars = () => ({ v, a });
	acts.change = () => a++;
	acts.reveal = () => (show = true);
</script>

<div data-el contenteditable="true" bind:this={el} bind:textContent={get, set}></div>
{#if show}{fire("z")}{/if}
