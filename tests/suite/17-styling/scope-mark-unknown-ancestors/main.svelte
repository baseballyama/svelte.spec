<script>
	let { unknown1, unknown2 } = $props();
</script>

<div class={unknown1}>
	<section class={unknown2}>
		<p>hello</p>
	</section>
</div>
<i class="probe"></i>

<style>
	:global(html) :global(body) .root p { color: red; }
	.probe { outline-style: dotted; }
</style>
