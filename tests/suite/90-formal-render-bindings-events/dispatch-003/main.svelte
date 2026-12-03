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
<svelte:body onclick={H('b', false)} />
<div id="e0" onclickcapture={H('e0c', false)} {@attach native('e0nc0', false, true)} {@attach native('e0n1', false, false)}>
	<nav id="e1" onclick={H('e1', false)}>
		<div id="e2" onclick={H('e2', false)} {@attach native('e2nc0', false, true)}></div>
	</nav>
</div>
<nav id="e3" onclick={H('e3', false)} {@attach managed('e3m0', false)}>
	<section id="e4" onclick={H('e4', false)} onclickcapture={H('e4c', false)} {@attach native('e4nc0', false, true)} {@attach native('e4nc1', false, true)}>
		<div id="e5" {@attach native('e5nc0', true, true)} {@attach native('e5nc1', false, true)}>
			<nav id="e6" {@attach native('e6nc0', false, true)} {@attach managed('e6m1', false)}></nav>
		</div>
		<article id="e7" {@attach managed('e7m0', false)} {@attach native('e7n1', true, false)}></article>
	</section>
</nav>
