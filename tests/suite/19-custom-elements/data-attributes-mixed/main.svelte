<script module>
	if (!customElements.get('ce-t-value-element')) {
		customElements.define(
			'ce-t-value-element',
			class extends HTMLElement {
				constructor() {
					super();
					this.attachShadow({ mode: 'open' });
				}

				set value(v) {
					if (this.__value !== v) {
						this.__value = v;
						this.shadowRoot.innerHTML = `<span>${v}</span>`;
					}
				}
			}
		);
	}
	if (!customElements.get('ce-t-value-builtin')) {
		customElements.define(
			'ce-t-value-builtin',
			class extends HTMLDivElement {
				constructor() {
					super();
					this.attachShadow({ mode: 'open' });
				}

				set value(v) {
					if (this.__value !== v) {
						this.__value = v;
						this.shadowRoot.innerHTML = `<span>${v}</span>`;
					}
				}
			},
			{ extends: 'div' }
		);
	}
</script>

<ce-t-undefined-element string="test" object={{ test: true }}></ce-t-undefined-element>
<a is="ce-t-undefined-link" string="test" object={{ test: true }}>link</a>

<ce-t-value-element value="test"></ce-t-value-element>
<ce-t-value-element {...{ value: 'test' }}></ce-t-value-element>
<div is="ce-t-value-builtin" value="test"></div>
