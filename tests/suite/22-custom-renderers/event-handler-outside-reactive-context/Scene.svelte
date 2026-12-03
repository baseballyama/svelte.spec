<svelte:options customRenderer="./renderer.js" />
<script>
	import { fire } from './renderer.js';
	let count = $state(0);
	let handled = $state(0);
	let trigger = $state(0);
	let node = null;
	function handler() {
		// reads count and writes handled: neither may become part of the calling reaction
		console.log('handler', count);
		handled += 1;
	}
	$effect(() => {
		console.log('effect');
		fire(node, 'ping');
	});
	const viaDerived = $derived.by(() => {
		if (trigger > 0) fire(node, 'ping');
		return trigger;
	});
	export function inc() { count += 1; }
	export function readDerived() { trigger += 1; return viaDerived; }
	export function getHandled() { return handled; }
</script>
<box onping={handler} {@attach (n) => { node = n; }}></box>
