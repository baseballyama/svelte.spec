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
<article id="e0" {@attach managed('e0m0', false)} {@attach native('e0nc1', false, true)}>
	<section id="e1"></section>
	<section id="e2" onclick={H('e2', false)} {@attach native('e2n0', false, false)}>
		<div id="e3" onclick={H('e3', false)}>
			<div id="e4" onclick={H('e4', false)} {@attach managed('e4m0', false)}></div>
			<article id="e5" onclick={H('e5', false)} {@attach native('e5nc0', false, true)}></article>
		</div>
		<article id="e6" onclickcapture={H('e6c', true)} {@attach managed('e6m0', false)}>
			<nav id="e7" onclick={H('e7', false)} onclickcapture={H('e7c', true)} {@attach native('e7n0', true, false)}></nav>
		</article>
	</section>
</article>
<div id="e8" {@attach managed('e8m0', false)}>
	<article id="e9" onclickcapture={H('e9c', false)} {@attach managed('e9m0', false)}>
		<div id="e10" onclick={H('e10', false)} onclickcapture={H('e10c', true)} {@attach native('e10n0', false, false)} {@attach managed('e10m1', false)}>
			<section id="e11" onclick={H('e11', true)} onclickcapture={H('e11c', false)} {@attach native('e11nc0', false, true)} {@attach native('e11n1', false, false)}></section>
		</div>
	</article>
	<div id="e12" onclickcapture={H('e12c', false)}>
		<article id="e13" onclickcapture={H('e13c', false)}>
			<section id="e14" {@attach native('e14n0', true, false)} {@attach native('e14n1', true, false)}></section>
			<nav id="e15" onclick={H('e15', false)} {@attach native('e15n0', false, false)} {@attach native('e15nc1', false, true)}></nav>
		</article>
		<article id="e16" onclick={H('e16', false)} {@attach managed('e16m0', false)}>
			<nav id="e17" onclick={H('e17', false)} {@attach native('e17n0', false, false)} {@attach native('e17nc1', false, true)}></nav>
			<article id="e18" onclick={H('e18', true)} {@attach native('e18n0', false, false)}></article>
		</article>
	</div>
</div>
