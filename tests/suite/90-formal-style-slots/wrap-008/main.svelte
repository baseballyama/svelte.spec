<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<span>t</span><Child>{#each [] as _}<span>t</span><span class="a">t</span>{:else}t{/each}{#each [1,2] as _}t{/each}<b slot="x">t</b></Child><div>t<i>t</i><Child><p class="c">t</p><b slot="x">t</b><div><span>t</span><i class="a">t</i></div></Child></div><i class="probe"></i>

<style>
	b ~ i ~ div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
