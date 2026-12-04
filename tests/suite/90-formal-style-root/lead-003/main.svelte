<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="c">t</p><p class="a" slot="x">t</p></Child><Child>{#each [1,2] as _}{#each [1] as _}t{:else}t{/each}{/each}<i slot="x">t</i></Child><i>t</i><Child>{#if on}{#each [] as _}t{:else}<div>t</div>{/each}{#if on}t<section class="a">t</section>{/if}{/if}<i slot="x">t</i></Child><i class="probe"></i>

<style>
	:root + section {
		border-top-style: dotted;
	}
	:root + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
