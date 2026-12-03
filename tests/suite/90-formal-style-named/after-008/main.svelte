<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><i class="a">t</i><Child><div>t</div><b slot="x">t</b><span>t</span>{#if off}<i class="a">t</i>{/if}</Child><Child><b slot="x">t</b><div class="c">{#each [1,2] as _}t{/each}</div></Child><i class="probe"></i>

<style>
	i + span + div {
		border-top-style: dotted;
	}
	section + i ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
