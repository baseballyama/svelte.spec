<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<figure><figcaption>c</figcaption><img src="a" alt="a"></figure>
<figure><img src="a" alt="a"><figcaption>c</figcaption></figure>
<figure><img src="a" alt="a"><figcaption>c</figcaption><p>p</p></figure>
<figure> <figcaption>c</figcaption> </figure>
<figure>text<figcaption>c</figcaption>text</figure>
<figure>&nbsp;<figcaption>c</figcaption>&nbsp;</figure>
<figure>&#12;<figcaption>c</figcaption><p>p</p></figure>
<figure><!-- c --><figcaption>c</figcaption><!-- d --></figure>
<figure><p>p</p><figcaption>c</figcaption><figcaption>d</figcaption><p>p</p></figure>
<figure><figcaption>c</figcaption><p>p</p><figcaption>d</figcaption></figure>
<figure>{x}<figcaption>c</figcaption>{x}</figure>
<figure>{#if x}<figcaption>c</figcaption>{/if}<p>p</p></figure>
<figure><p>p</p><FIGCAPTION>c</FIGCAPTION><p>p</p></figure>
<figure>
	<figcaption>c</figcaption>
	<p>p</p>
</figure>
<figure><p>p</p><figcaption>c</figcaption><p>p</p></figure>
