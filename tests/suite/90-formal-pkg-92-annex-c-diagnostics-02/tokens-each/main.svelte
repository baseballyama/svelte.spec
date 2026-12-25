<script>
	let { x, tag, rest, Child } = $props();
	function f() {}
</script>

<div role="link widget WIDGET generic widget">x</div>
<div role="link bogus BOGUS generic bogus">x</div>
<button role="link button BUTTON generic button">x</button>
<header role="link banner BANNER generic banner">x</header>
<div role="link heading HEADING generic heading">x</div>
<div role="link link LINK generic link" onkeyup={f}>x</div>
<button role="link article ARTICLE generic article">x</button>
<p role="none link LINK generic link">x</p>
