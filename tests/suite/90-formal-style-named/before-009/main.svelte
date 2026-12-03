<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}{#if off}<span>t</span>{/if}<div class="a"><i class="c">t</i></div>{:else}{#each [1,2] as _}<p>t</p>{/each}{/each}<b slot="x">t</b></Child><Child><b slot="x">t</b>{#each [1] as _}<i class="a">t</i>{/each}</Child><Child><b slot="x">t</b><span>t</span></Child><i class="probe"></i>

<style>
	b + div ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
