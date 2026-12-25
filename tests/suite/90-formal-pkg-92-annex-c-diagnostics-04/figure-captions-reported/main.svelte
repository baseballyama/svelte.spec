<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<figure><p>p</p><figcaption>c</figcaption><figcaption>c</figcaption></figure>
<figure><p>p</p><figcaption>c</figcaption><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p>{#if x}<figcaption>c</figcaption>{/if}<figcaption>c</figcaption><p>p</p></figure>
<figure {...rest}><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure aria-label="l"><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure aria-hidden="true"><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure title="t"><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figure><p>p</p><figcaption>c</figcaption><p>p</p></figure><p>p</p></figure>
