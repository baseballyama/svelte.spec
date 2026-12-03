<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p>tt<Child><section class="c">t</section><b slot="x">t</b>{#each [1] as _}{#each [1] as _}t<span class="c">t</span>{/each}{:else}<section><span class="a">t</span></section>{/each}</Child><i class="probe"></i>

<style>
	section + p {
		border-top-style: dotted;
	}
	p + .c {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
