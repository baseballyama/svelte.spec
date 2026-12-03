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

<svelte:window onclick={H('w', false)} />
<svelte:document onclick={H('d', false)} />
<svelte:body onclick={H('b', false)} />
<nav id="e0" onclickcapture={H('e0c', false)} {@attach managed('e0m0', true)}>
	<article id="e1" onclick={H('e1', false)} onclickcapture={H('e1c', true)} {@attach managed('e1m0', true)} {@attach native('e1nc1', false, true)}>
		<section id="e2" onclick={H('e2', false)}></section>
	</article>
	<article id="e3" onclick={H('e3', true)} {@attach native('e3n0', false, false)} {@attach managed('e3m1', false)}></article>
</nav>
