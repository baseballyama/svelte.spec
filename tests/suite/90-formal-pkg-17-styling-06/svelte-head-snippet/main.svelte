{#snippet s()}<p>x</p>{/snippet}
<svelte:head><link><meta>{@render s()}</svelte:head>
<p>x</p>
<h1 class="probe">x</h1>

<style>
	meta + p { border-top-style: dotted; }
	meta { border-right-style: dotted; }
	link + meta { border-bottom-style: dotted; }
	link + p { border-left-style: dotted; }
	p { float: left; }
	.probe { outline-style: dotted; }
</style>
