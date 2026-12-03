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

<svelte:window onclickcapture={H('wc', false)} />
<svelte:document onclickcapture={H('dc', false)} />
<div id="e0">
	<article id="e1" onclick={H('e1', true)} onclickcapture={H('e1c', false)} {@attach native('e1n0', true, false)} {@attach native('e1n1', false, false)}>
		<nav id="e2" onclick={H('e2', false)} {@attach native('e2n0', false, false)} {@attach native('e2nc1', false, true)}>
			<div id="e3" {@attach native('e3n0', false, false)}></div>
			<article id="e4" onclick={H('e4', true)} {@attach native('e4nc0', false, true)}></article>
		</nav>
	</article>
</div>
