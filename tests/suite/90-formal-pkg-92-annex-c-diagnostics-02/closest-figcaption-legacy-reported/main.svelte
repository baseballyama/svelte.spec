<script>
	let x, tag, Child;
	function f() {}
</script>

<div><slot><figcaption>x</figcaption></slot></div>
<figure><div><slot><figcaption>x</figcaption></slot></div></figure>
<slot><figcaption>x</figcaption></slot>
<Child><svelte:fragment slot="a"><figcaption>x</figcaption></svelte:fragment></Child>
<figure><template shadowrootmode="open"><slot><slot><figcaption>x</figcaption></slot></slot></template></figure>
