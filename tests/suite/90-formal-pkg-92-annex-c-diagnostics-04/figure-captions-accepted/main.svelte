<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<figure></figure>
<figure><p>p</p></figure>
<figure><figcaption>c</figcaption></figure>
<figure><figcaption>c</figcaption><figcaption>c</figcaption></figure>
<figure><figcaption>c</figcaption><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p>{#if x}<figcaption>c</figcaption>{/if}<p>p</p></figure>
<figure><p>p</p><div><figcaption>c</figcaption></div><p>p</p></figure>
<figure><p>p</p><Comp><figcaption>c</figcaption></Comp><p>p</p></figure>
<div><p>p</p><figcaption>c</figcaption><p>p</p></div>
<svelte:element this={'figure'}><p>p</p><figcaption>c</figcaption><p>p</p></svelte:element>
