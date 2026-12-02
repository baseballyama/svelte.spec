<div on:click={() => console.log('div bubble')} on:click|capture={() => console.log('div capture')}>
	<button on:click={() => console.log('button')}>x</button>
</div>
