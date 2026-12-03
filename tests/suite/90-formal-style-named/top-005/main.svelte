<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b>{#if off}<i>t</i><i>t</i>{:else}{#each [1,2] as _}t{/each}{/if}{#each [1] as _}{#each [1] as _}t{/each}{/each}{#if on}t<section class="c"><i class="c">t</i></section>{/if}</Child><p>t</p><i class="probe"></i>

<style>
	b + p {
		border-top-style: dotted;
	}
	b + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
