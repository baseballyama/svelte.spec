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

<svelte:window onclick={H('w', false)} onclickcapture={H('wc', false)} />
<svelte:document onclickcapture={H('dc', false)} />
<svelte:body onclick={H('b', false)} />
<div id="e0" onclick={H('e0', false)} {@attach native('e0nc0', false, true)} {@attach managed('e0m1', false)}>
	<nav id="e1" onclick={H('e1', false)}>
		<nav id="e2" onclick={H('e2', false)} {@attach managed('e2m0', false)} {@attach native('e2nc1', false, true)}></nav>
	</nav>
</div>
<article id="e3" onclick={H('e3', true)} {@attach native('e3nc0', true, true)}>
	<div id="e4">
		<article id="e5" onclick={H('e5', false)} onclickcapture={H('e5c', false)}>
			<nav id="e6" onclick={H('e6', false)} {@attach managed('e6m0', true)} {@attach managed('e6m1', false)}></nav>
		</article>
		<section id="e7"></section>
	</div>
</article>
