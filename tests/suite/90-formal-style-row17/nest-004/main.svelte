<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<Child>t<b class="a" slot="x">t</b>{#each [1,2] as _}{#each [1,2] as _}<i>t</i>t{:else}<p>t</p>{/each}<i class="a">t</i>{/each}<p>t</p></Child><Child><p class="c" slot="x">t</p>{#each [1,2] as _}{#if off}t<div>t</div>{/if}<span class="a">t</span>{/each}<span class="a">t</span>t</Child><i class="probe"></i>

<style>
	.a {
		i {
			border-top-style: dotted;
		}
	}
	b {
		i {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
