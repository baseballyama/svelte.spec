<script>
	let { f } = $props();
</script>

<div aria-activedescendant="i"></div>
<meta aria-hidden="true" />
<input type="text" autocomplete="nope" autofocus />
<meta role="button" />
<div onclick={f}></div>
<button></button>
<figure><p>x</p><figcaption>y</figcaption><p>z</p></figure>
<div><figcaption>y</figcaption></div>
<div aria-label></div>
<div aria-hidden="maybe" aria-labelledby></div>
<div role="heading" aria-level="x"></div>
<div aria-live="x" aria-relevant="x"></div>
<div role="checkbox" aria-checked="x" tabindex="0"></div>
<div role="button" onclick={f} onkeydown={f}></div>
<label>x</label>
<div scope="col"></div>
<h2></h2>
<div role="widget"></div>
<button role="article">x</button>
<li onclick={f} onkeydown={f}>x</li>
<h3 role="button" tabindex="0">x</h3>
<div tabindex="0">x</div>
<nav role="navigation">x</nav>
<div role="article" aria-checked="true"></div>
<a href="/" aria-checked="true">x</a>
