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
<svelte:document onclick={H('d', false)} />
<svelte:body onclick={H('b', false)} onclickcapture={H('bc', false)} />
<nav id="e0" onclick={H('e0', false)}>
	<div id="e1" onclickcapture={H('e1c', false)} {@attach native('e1nc0', true, true)}>
		<nav id="e2"></nav>
	</div>
	<nav id="e3" onclick={H('e3', true)} {@attach native('e3n0', true, false)} {@attach native('e3nc1', false, true)}>
		<div id="e4" onclick={H('e4', true)}></div>
	</nav>
</nav>
