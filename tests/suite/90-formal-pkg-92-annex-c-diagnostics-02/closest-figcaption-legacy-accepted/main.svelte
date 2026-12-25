<script>
	let x, tag, Child;
	function f() {}
</script>

<figure><slot><figcaption>x</figcaption></slot></figure>
<figure><svelte:component this={Child}><figcaption>x</figcaption></svelte:component></figure>
<figure><slot shadowrootmode="open"><slot><figcaption>x</figcaption></slot></slot></figure>
<figure><slot><slot name="b"><figcaption>x</figcaption></slot></slot></figure>
<figure><svelte:element this={tag} shadowrootmode="open"><slot><figcaption>x</figcaption></slot></svelte:element></figure>
