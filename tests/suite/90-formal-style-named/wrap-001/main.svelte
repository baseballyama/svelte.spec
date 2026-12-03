<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<p class="a">t</p>{#if off}{#each [1,2] as _}t{:else}<section class="c">t</section>{/each}{:else}<section class="c"><p class="a">t</p>tt</section>{/if}{/each}<Child><b slot="x">t</b>{#each [] as _}<i>t</i>{:else}{#if on}tt{:else}t<i class="c">t</i>{/if}{/each}{#each [1,2] as _}<p class="c">t</p>{/each}</Child><i class="probe"></i>

<style>
	p + section {
		border-top-style: dotted;
	}
	b + i + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
