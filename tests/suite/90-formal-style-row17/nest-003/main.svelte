<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>{#each [] as _}<i>t</i>{#if off}<i class="a">t</i><div class="a">t</div>{/if}{:else}<i>t</i>{/each}<div>t</div></div><Child><span class="c">t</span><i slot="x">t</i><section><i class="c">t</i><i>t</i></section></Child><span>t</span><i class="probe"></i>

<style>
	div {
		i {
			border-top-style: dotted;
		}
	}
	i {
		span {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
