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
<section id="e0" onclick={H('e0', false)} {@attach managed('e0m0', false)}>
	<section id="e1">
		<div id="e2" {@attach native('e2nc0', false, true)} {@attach native('e2n1', true, false)}>
			<nav id="e3" onclick={H('e3', false)} {@attach native('e3n0', true, false)}></nav>
		</div>
		<div id="e4" onclick={H('e4', false)}>
			<div id="e5" {@attach managed('e5m0', false)} {@attach native('e5nc1', false, true)}></div>
		</div>
	</section>
</section>
