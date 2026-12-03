<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div><img src="a"><span><img src="b"></span></div>
<figure><img src="a" alt="a"><div><figcaption>c</figcaption></div></figure>
<section><header role="banner">x</header><footer role="contentinfo">y</footer></section>
<section><div><header role="banner">x</header></div></section>
