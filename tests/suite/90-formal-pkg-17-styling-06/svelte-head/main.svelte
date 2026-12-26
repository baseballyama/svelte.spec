<script>
	const yes = Date.now() > 0;
</script>

<svelte:head><link class="a">{#if yes}<meta class="a">{/if}</svelte:head>
<p class="a">x</p>
<h1 class="probe">x</h1>

<style>
	link { border-top-style: dotted; }
	meta { border-right-style: dotted; }
	link ~ p { border-bottom-style: dotted; }
	link + meta { border-left-style: dotted; }
	.a { float: left; }
	* { clear: both; }
	.probe { outline-style: dotted; }
</style>
