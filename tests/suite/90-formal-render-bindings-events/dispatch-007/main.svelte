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
<div id="e0" onclickcapture={H('e0c', false)} {@attach managed('e0m0', true)} {@attach managed('e0m1', false)}>
	<div id="e1" {@attach managed('e1m0', false)}>
		<article id="e2" onclick={H('e2', false)} {@attach native('e2n0', false, false)} {@attach native('e2nc1', false, true)}></article>
	</div>
</div>
<nav id="e3" {@attach native('e3n0', false, false)}>
	<div id="e4" onclick={H('e4', false)} {@attach managed('e4m0', false)} {@attach native('e4nc1', false, true)}></div>
	<nav id="e5" {@attach managed('e5m0', false)}>
		<section id="e6" onclick={H('e6', false)}>
			<article id="e7" onclickcapture={H('e7c', false)}></article>
		</section>
		<div id="e8" onclick={H('e8', false)} onclickcapture={H('e8c', false)} {@attach native('e8n0', false, false)}>
			<section id="e9" {@attach managed('e9m0', false)}></section>
			<nav id="e10" onclick={H('e10', false)}></nav>
		</div>
	</nav>
</nav>
