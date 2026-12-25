<script>
	let x, tag, Child;
	function f() {}
</script>

<div><slot><header role="banner">x</header></slot></div>
<section><div><slot><header role="banner">x</header></slot></div></section>
<slot><header role="banner">x</header></slot>
<Child><svelte:fragment slot="a"><header role="banner">x</header></svelte:fragment></Child>
<section><template shadowrootmode="open"><slot><slot><header role="banner">x</header></slot></slot></template></section>
