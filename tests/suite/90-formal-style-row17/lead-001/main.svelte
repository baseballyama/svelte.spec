<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><Child><p class="a" slot="x">t</p><span class="a">t</span>{#each [1,2] as _}{#if on}<section class="c">t</section>{:else}<p class="c">t</p>{/if}{/each}<i class="c">t</i></Child><div>t</div><span>t</span><i class="probe"></i>

<style>
	.a {
		> .a {
			border-top-style: dotted;
		}
	}
	i {
		+ p {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
