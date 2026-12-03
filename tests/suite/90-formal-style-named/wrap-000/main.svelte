<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><Child>{#each [1,2] as _}<div>t</div>t{/each}<b slot="x">t</b>{#each [] as _}t<span>t</span>{/each}<span>t</span></Child></section>t<span>t</span><i>t</i><i class="probe"></i>

<style>
	.a ~ i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
