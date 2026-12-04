<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><div>t</div><b class="c" slot="x">t</b></Child><p>t</p><section>t</section><i class="probe"></i>

<style>
	b ~ :root {
		border-top-style: dotted;
	}
	.a + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
