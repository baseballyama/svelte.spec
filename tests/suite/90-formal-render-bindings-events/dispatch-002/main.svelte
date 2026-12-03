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
<div id="e0" onclick={H('e0', false)}>
	<div id="e1" onclick={H('e1', false)} {@attach managed('e1m0', false)} {@attach managed('e1m1', false)}>
		<div id="e2" onclick={H('e2', false)} onclickcapture={H('e2c', false)} {@attach managed('e2m0', false)} {@attach native('e2nc1', false, true)}>
			<section id="e3" onclick={H('e3', true)} {@attach native('e3nc0', false, true)}></section>
			<section id="e4" onclickcapture={H('e4c', false)}></section>
		</div>
		<section id="e5" onclickcapture={H('e5c', false)} {@attach native('e5n0', false, false)}>
			<section id="e6"></section>
			<article id="e7"></article>
		</section>
	</div>
</div>
<div id="e8" onclick={H('e8', true)} {@attach managed('e8m0', false)}>
	<nav id="e9" onclick={H('e9', true)} {@attach managed('e9m0', true)} {@attach native('e9nc1', true, true)}>
		<article id="e10" onclick={H('e10', false)} {@attach native('e10nc0', false, true)}></article>
		<nav id="e11" onclick={H('e11', false)} {@attach native('e11n0', false, false)}>
			<section id="e12" {@attach native('e12nc0', true, true)}></section>
		</nav>
	</nav>
	<div id="e13" {@attach native('e13nc0', false, true)} {@attach native('e13nc1', false, true)}></div>
</div>
