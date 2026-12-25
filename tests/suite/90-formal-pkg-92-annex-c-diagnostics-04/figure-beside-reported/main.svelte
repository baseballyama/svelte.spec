<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<figure>&nbsp;<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>&nbsp;</figure>
<figure>&#12;<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>&#12;</figure>
<figure>&#x200B;<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>&#x200B;</figure>
<figure>x<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>x</figure>
<figure>{x}<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>{x}</figure>
<figure>{#if x}{/if}<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>{#if x}{/if}</figure>
<figure>{@html x}<figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption>{@html x}</figure>
<figure><p>p</p><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><!-- c --><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption><p>p</p><!-- c --></figure>
<figure><Comp></Comp><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption><Comp></Comp></figure>
<figure><svelte:element this={'figcaption'}>c</svelte:element><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption><svelte:element this={'figcaption'}>c</svelte:element></figure>
<figure><b>{#if x}<i>c</i>{/if}</b><figcaption>c</figcaption><p>p</p></figure>
<figure><p>p</p><figcaption>c</figcaption><b>{#if x}<i>c</i>{/if}</b></figure>
