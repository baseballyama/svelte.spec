<script>
	export let box;
</script>

<div><slot name="box1" {box} /></div>
<div><slot name="box2" width={box.width} height={box.height} /></div>
<div><slot {box} /></div>
