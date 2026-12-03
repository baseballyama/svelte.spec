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
<svelte:document onclickcapture={H('dc', false)} />
<nav id="e0" onclick={H('e0', false)} {@attach native('e0n0', false, false)} {@attach native('e0n1', false, false)}>
	<article id="e1">
		<section id="e2" {@attach managed('e2m0', true)} {@attach managed('e2m1', false)}>
			<section id="e3" onclick={H('e3', false)}></section>
		</section>
		<div id="e4"></div>
	</article>
</nav>
