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
<svelte:document onclick={H('d', false)} onclickcapture={H('dc', false)} />
<svelte:body onclick={H('b', false)} onclickcapture={H('bc', false)} />
<div id="e0" onclick={H('e0', true)} {@attach native('e0nc0', false, true)} {@attach managed('e0m1', false)}>
	<section id="e1" {@attach native('e1nc0', false, true)}>
		<nav id="e2" onclick={H('e2', false)} {@attach native('e2n0', true, false)}>
			<nav id="e3" onclick={H('e3', false)} {@attach managed('e3m0', true)}></nav>
			<nav id="e4" onclickcapture={H('e4c', false)} {@attach native('e4nc0', false, true)} {@attach native('e4nc1', true, true)}></nav>
		</nav>
		<nav id="e5" onclick={H('e5', false)} onclickcapture={H('e5c', false)} {@attach native('e5n0', false, false)} {@attach native('e5nc1', false, true)}>
			<section id="e6" onclick={H('e6', false)} {@attach native('e6nc0', false, true)}></section>
			<section id="e7" {@attach native('e7nc0', false, true)}></section>
		</nav>
	</section>
	<nav id="e8" onclick={H('e8', false)} {@attach native('e8nc0', false, true)}>
		<nav id="e9" onclick={H('e9', true)} {@attach native('e9nc0', false, true)}></nav>
	</nav>
</div>
