<script>
	let x, tag, Child;
	function f() {}
</script>

<section><slot><header role="banner">x</header></slot></section>
<section><svelte:component this={Child}><header role="banner">x</header></svelte:component></section>
<section><slot shadowrootmode="open"><slot><header role="banner">x</header></slot></slot></section>
<section><slot><slot name="b"><header role="banner">x</header></slot></slot></section>
<section><svelte:element this={tag} shadowrootmode="open"><slot><header role="banner">x</header></slot></svelte:element></section>
