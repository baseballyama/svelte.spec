<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><p class="a">t</p><Child><b slot="x">t</b>{#each [1,2] as _}{#each [1,2] as _}t{/each}<p>t</p>{/each}{#each [1,2] as _}{#if on}tt{/if}{:else}<span>t</span>{/each}<div>t</div></Child>t<i class="probe"></i>

<style>
	span + .a + b {
		border-top-style: dotted;
	}
	span + p + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
