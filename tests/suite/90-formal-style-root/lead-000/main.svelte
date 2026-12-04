<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c">t</section><section>t</section><Child>{#each [1,2] as _}<div class="c">t</div>{/each}<i slot="x">t</i></Child><i class="probe"></i>

<style>
	:root + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
