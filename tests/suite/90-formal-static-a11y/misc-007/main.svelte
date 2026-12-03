<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div contenteditable onclick={f} role="article">x</div>
<p contenteditable onclick={f}>x</p>
<p onclick={f}>x</p>
<p onclick={f} role="note">x</p>
<article onkeydown={f}>x</article>
<section aria-labelledby="s" onclick={f}>x</section>
<section onclick={f}>x</section>
