<div onclick={() => console.log('outer')}>
	<div onclick={() => console.log('middle')}>
		<button onclick={() => console.log('button')}><span>x</span></button>
	</div>
</div>
