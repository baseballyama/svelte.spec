<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}t{/each}<b slot="x">t</b></Child>{#each [] as _}{#if off}{#if off}<span>t</span>{/if}{#each [1] as _}t{/each}{/if}<div class="c">t</div>{/each}<i class="probe"></i>

<style>
	:global(body) .a + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
