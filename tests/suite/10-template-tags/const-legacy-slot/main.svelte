<script>
	import Component from './Component.svelte';
	let box = { width: 3, height: 4 };
	let constant = 10;
</script>

<button on:click={() => { box = { width: 5, height: 6 }; constant = 1; }}>change</button>
<Component {box}>
	<svelte:fragment slot="box1" let:box>
		{@const area = box.width * box.height * constant}
		<p>{area}</p>
	</svelte:fragment>
	<p slot="box2" let:width let:height>
		{@const [w, h] = [width * constant, height]}
		{w}+{h}
	</p>
	<svelte:fragment let:box={{ width, height }}>
		{@const sum = width + height + constant}
		<p>{sum}</p>
	</svelte:fragment>
</Component>
