<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p>{#each [1] as _}<i class="a">t</i>{/each}<Child><b slot="x">t</b><p>t</p>{#each [1,2] as _}<span>t</span>t{/each}</Child>{#if on}<span class="a">t</span>{#each [1,2] as _}t{:else}{#each [] as _}<section class="c">t</section><i class="a">t</i>{/each}{/each}{/if}<i class="probe"></i>

<style>
	p + i + b {
		border-top-style: dotted;
	}
	i + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
