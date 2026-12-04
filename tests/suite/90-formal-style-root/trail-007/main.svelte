<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><p class="c">t</p><div><section class="a">{#each [] as _}<i class="c">t</i><section>t</section>{/each}<Child><b class="c" slot="x">t</b>tt</Child><span>t</span></section></div><i class="probe"></i>

<style>
	span > :root {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
