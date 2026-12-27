<script>
	let { f, x } = $props();
</script>

<img /><img alt="a photo of a picture" src="a.png" />
<div accesskey="a" aria-foo="1" aria-bar="2" tabindex="1"></div>
<div role="foo bar"></div>
<div role="checkbox slider" tabindex="0"></div>
<a href="#" accesskey="b">a</a>
<a href="/a" accesskey="c">a</a>
<h2 aria-hidden="true"></h2>
<div onclick={f} onmouseover={f} onmouseout={f}></div>
<button onclick={f} onmouseover={f} onfocus={f}>a</button>
<!-- svelte-ignore a11y_missing_attribute -->
<div><img /><marquee>a</marquee><blink>b</blink></div>
{#if x}<img />{:else}<img alt="a" />{/if}
{#snippet s()}<video src="a.mp4"></video>{/snippet}
{@render s()}
