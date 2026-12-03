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
<article id="e0" onclick={H('e0', false)}>
	<article id="e1" onclick={H('e1', false)} {@attach native('e1nc0', false, true)}>
		<article id="e2" {@attach native('e2n0', true, false)} {@attach managed('e2m1', false)}>
			<div id="e3" {@attach native('e3n0', false, false)} {@attach native('e3n1', false, false)}></div>
			<article id="e4" {@attach native('e4n0', false, false)}></article>
		</article>
	</article>
</article>
<nav id="e5">
	<nav id="e6" onclick={H('e6', false)} {@attach native('e6n0', true, false)}>
		<article id="e7" onclick={H('e7', false)} {@attach native('e7n0', true, false)} {@attach native('e7nc1', false, true)}></article>
		<article id="e8" {@attach native('e8nc0', false, true)}></article>
	</nav>
	<article id="e9" onclick={H('e9', false)} onclickcapture={H('e9c', false)}></article>
</nav>
