<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}<span>t</span>{/each}<Child><b class="a" slot="x">t</b>{#if off}<div class="c"><p>t</p><i>t</i></div>{:else}{#each [1,2] as _}t<section class="a">t</section>{:else}t{/each}<p>t</p>{/if}<span class="a">t</span></Child><i class="a">t</i><i class="probe"></i>

<style>
	div {
		i {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
