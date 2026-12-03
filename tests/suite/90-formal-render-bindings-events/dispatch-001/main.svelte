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

<svelte:document onclick={H('d', false)} />
<section id="e0" onclick={H('e0', false)} {@attach native('e0nc0', false, true)} {@attach native('e0nc1', true, true)}>
	<div id="e1" {@attach native('e1n0', false, false)}></div>
	<article id="e2" onclick={H('e2', true)} {@attach native('e2nc0', true, true)} {@attach managed('e2m1', false)}>
		<nav id="e3" onclick={H('e3', false)}>
			<article id="e4" {@attach native('e4nc0', false, true)}></article>
		</nav>
		<nav id="e5" onclick={H('e5', false)} {@attach native('e5n0', false, false)}>
			<section id="e6"></section>
		</nav>
	</article>
</section>
<div id="e7" onclickcapture={H('e7c', false)}>
	<section id="e8" onclick={H('e8', false)} onclickcapture={H('e8c', false)}>
		<section id="e9" onclick={H('e9', false)} {@attach managed('e9m0', false)} {@attach managed('e9m1', false)}></section>
		<div id="e10" onclick={H('e10', false)} {@attach native('e10nc0', false, true)} {@attach native('e10nc1', false, true)}>
			<article id="e11" onclickcapture={H('e11c', false)} {@attach native('e11nc0', false, true)}></article>
			<article id="e12" onclick={H('e12', false)} {@attach native('e12nc0', false, true)}></article>
		</div>
	</section>
</div>
