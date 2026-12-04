<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><section>t</section><b slot="x">t</b></Child><Child><b slot="x">t</b>{#each [1,2] as _}{#each [1,2] as _}t{:else}<span>t</span>{/each}{:else}{#each [1,2] as _}<i class="c">t</i>t{/each}{/each}</Child><i class="probe"></i>

<style>
	b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
