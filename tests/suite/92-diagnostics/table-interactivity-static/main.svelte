<script>
	let { tag, f } = $props();
</script>

<div onclick={f} onkeydown={f}>x</div>
<span onclick={f} onkeydown={f}>x</span>
<header onclick={f} onkeydown={f}>x</header>
<section onclick={f} onkeydown={f}>x</section>
<b onclick={f} onkeydown={f}>x</b>
<iframe title="x" onclick={f} onkeydown={f}>x</iframe>
<object title="x" onclick={f} onkeydown={f}>x</object>
<body onclick={f} onkeydown={f}>x</body>
<svg onclick={f} onkeydown={f}>x</svg>
<my-element onclick={f} onkeydown={f}>x</my-element>
<keygen onclick={f} onkeydown={f} />
<link onclick={f} onkeydown={f} />
<a id="x" onclick={f} onkeydown={f}>x</a>
<area alt="x" onclick={f} onkeydown={f} />
<svelte:element this={tag} onclick={f} onkeydown={f}></svelte:element>
