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
<nav id="e0" onclick={H('e0', true)} {@attach native('e0n0', false, false)}>
	<nav id="e1" onclick={H('e1', false)} onclickcapture={H('e1c', false)}></nav>
	<nav id="e2" onclickcapture={H('e2c', true)}>
		<section id="e3" {@attach native('e3n0', false, false)}>
			<div id="e4" onclick={H('e4', false)} {@attach managed('e4m0', false)} {@attach native('e4n1', true, false)}></div>
		</section>
		<section id="e5" onclick={H('e5', false)}>
			<section id="e6" onclick={H('e6', false)} {@attach native('e6nc0', false, true)}></section>
			<section id="e7" onclick={H('e7', false)} {@attach managed('e7m0', true)}></section>
		</section>
	</nav>
</nav>
