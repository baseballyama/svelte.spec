<svelte:window onclick={() => console.log('window')} />
<svelte:document onclick={() => console.log('document')} />
<svelte:body onclick={() => console.log('body')} />

<div onclick={() => console.log('div')}>
	<button onclick={() => console.log('button')}>x</button>
	<p onclick={(e) => { console.log('p stop'); e.stopPropagation(); }}>y</p>
</div>
