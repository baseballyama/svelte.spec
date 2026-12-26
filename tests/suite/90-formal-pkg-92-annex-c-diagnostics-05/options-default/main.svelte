<script>
	let n = 1;
	const f = () => {};
</script>

<img src="a">
<p accesskey="a" tabindex="5"></p>
{#if true}<svelte:element this={'b'} role="foo"></svelte:element><a href="#">x</a>{/if}
<marquee>x</marquee>
<h1></h1>
<div onclick={f}>{n}</div>
<label>x</label>
<button></button>
<ul role="tab"></ul>
<figure>x<figcaption>c</figcaption>x</figure>
<input type="text" autocomplete="bogus" aria-checked="a">
