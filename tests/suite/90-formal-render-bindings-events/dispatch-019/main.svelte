<script>
	import { on } from 'svelte/events';
	// a handler logs its label and may stop propagation
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	// a native listener, added with addEventListener
	const native = (label, stop, capture) => (node) => {
		const f = H(label, stop);
		node.addEventListener('click', f, capture);
		return () => node.removeEventListener('click', f, capture);
	};
	// a managed listener, added with `on` (sec-addmanagedlistener)
	const managed = (label, stop) => (node) => on(node, 'click', H(label, stop));
</script>

<svelte:body onclick={H('b', false)} onclickcapture={H('bc', false)} />
<div id="e0" onclick={H('e0', false)} {@attach native('e0nc0', true, true)} {@attach native('e0n1', false, false)}>
	<section id="e1" onclick={H('e1', false)} {@attach native('e1nc0', false, true)} {@attach native('e1n1', false, false)}></section>
</div>
