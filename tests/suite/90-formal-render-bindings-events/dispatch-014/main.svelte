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

<svelte:body onclickcapture={H('bc', false)} />
<nav id="e0" {@attach native('e0nc0', false, true)}>
	<div id="e1" onclick={H('e1', false)} {@attach managed('e1m0', false)}>
		<nav id="e2" {@attach managed('e2m0', false)} {@attach managed('e2m1', false)}></nav>
	</div>
</nav>
<section id="e3" {@attach native('e3n0', false, false)}>
	<div id="e4" onclick={H('e4', false)} {@attach managed('e4m0', false)} {@attach native('e4n1', false, false)}></div>
</section>
